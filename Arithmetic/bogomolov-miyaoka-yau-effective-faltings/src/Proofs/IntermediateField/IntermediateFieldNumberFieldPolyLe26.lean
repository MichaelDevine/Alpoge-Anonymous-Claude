module
public import Proofs.NumberField.NumberFieldPoly5
public import Proofs.Finset.FinsetCardCoeffDefs
public import Proofs.Computability.ComputableLe6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly40
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe32
public import Proofs.NumberField.NumberFieldPolyLe
import Proofs.NumberField.NumberFieldPolyLe2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

private theorem aux_le_lem_353 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b x : ℕ} (hx : x ≤ aux_sym_1727^[2] G (G^[35] b)) :
    x ≤ aux_sym_1727^[6] G b := by
  have h₁ : G^[35] b ≤ (aux_sym_1727^[2] G)^[1] b :=
    hG.aux_le_lem_8421 (k := 1) (hG.aux_le_lem_498 (n := 35) (by norm_num) le_rfl) (by norm_num)
  have h₂ : x ≤ (aux_sym_1727^[2] G)^[2] b := hG.aux_le_lem_10429 (k := 2) le_rfl (hx.trans ((hG.aux_sym_9103 2).1 h₁))
  exact hG.aux_le_lem_8421 (hG.aux_le_lem_2422 (n := 2) (by norm_num) h₂) (by norm_num)

private theorem mem_of_number_field_lem_8 {F : Type} [Field F] [NumberField F] (J : ℝ) (x : Unit → F) :
    x ∈ AuxNs2579 (fun _ : Unit => F) (fun _ => J) :=
  AuxNs2579.aux_iff_lem_47.2 ⟨|ht (x ())|, fun ⟨⟩ =>
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (le_max_left _ _))⟩

theorem aux_sym_2482.aux_lem_19284 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g d b : ℕ} (hg : 2 ≤ g) (hgb : g ≤ b)
    (hd : d ≤ b) {X : aux_sym_2482 g d} {J B : ℝ} {e : Fin (aux_sym_8316 g d) → X.K} (hX : X.auxDef_12194 (auxDef_3974 g))
    (aux_sym_5952 : X.size ≤ J) (he : X.AuxNs63 J e)
    (h : ∀ s : AuxNs1294, s.AuxNs670 → s.AuxNs5898 (aux_sym_1727^[6] G b) → ∀ V : AuxStruct320 s d Unit,
      V.AuxNs5898 (aux_sym_1727^[6] G b) → V.J () = J → (V.X ()).size = X.size → (V.X ()).AuxNs154 B) :
    X.AuxNs154 B := by
  classical
  have hcov : ∃ (la la' : aux_sym_6503 g d) (E₀ E₁ : X.F[X][Y]), X.AuxNs6201 e la E₀ ∧ X.AuxNs6201 e la' E₁ ∧
      X.AuxNs295 e la la' E₀ E₁ ∧
      ∀ P : aux_sym_360 X.aux_sym_354 X.L, P.aux_sym_61 (algebraMap X.K X.L (auxDef_11738 e la 0)) + X.aux_sym_7840 P ≤ 1 :=
    aux_sym_2482.aux_lem_18817 hg le_rfl he.span_eq
  obtain ⟨la, la', E₀, E₁, h_step_35869, h_step_20940, hC, hS⟩ := hcov
  let γ : Fin 2 ⊕ aux_sym_6503 g d → aux_sym_6503 g d := Sum.elim ![la, la']
    fun ga => if ∃ E, X.AuxNs6201 e ga E then ga else la
  have hγ : ∀ c, ∃ E, X.AuxNs6201 e (γ c) E := by
    intro c
    rcases c with k | ga
    · fin_cases k
      · exact ⟨_, h_step_35869⟩
      · exact ⟨_, h_step_20940⟩
    · by_cases hga : ∃ E, X.AuxNs6201 e ga E
      · simp [γ, hga]
      · simpa [γ, hga] using (⟨_, h_step_35869⟩ : ∃ E, X.AuxNs6201 e la E)
  let aux_sym_5600 : Fin (2 * (8 * g - 8) ^ 2 + 2) → X.F :=
    Fin.append (polyEvalDef_6 (2 * (8 * g - 8) ^ 2)
      (polyDef_12 (2 * (8 * g - 8) ^ 2) (polyDef_142 (8 * g - 8) E₀))) ![0, 1]
  obtain ⟨r, first, h_step_35130⟩ := aux_iff_lem_1528 fun i j => aux_sym_5600 i = aux_sym_5600 j
  obtain ⟨hinj, aux_sym_3246⟩ := h_step_35130 X.F aux_sym_5600 fun _ _ => Iff.rfl
  have aux_sym_4352 : 2 ≤ r := by
    obtain ⟨k₀, hk₀⟩ := aux_sym_3246 (Fin.natAdd _ 0)
    obtain ⟨k₁, hk₁⟩ := aux_sym_3246 (Fin.natAdd _ 1)
    have hk : k₀ ≠ k₁ := fun h_step_3248 => by
      rw [h_step_3248, hk₁] at hk₀
      simp [aux_sym_5600] at hk₀
    by_contra hlt
    exact hk (Fin.ext (by have := k₀.2; have := k₁.2; omega))
  have hrN : r ≤ 2 * (8 * g - 8) ^ 2 + 2 := by
    simpa using Fintype.card_le_of_injective first hinj.of_comp
  have hg₀ : g ≤ G^[0] b := hgb
  have hd₀ : d ≤ G^[0] b := hd
  have hn : 8 * g - 8 ≤ G^[3] b := aux_le_lem_5056 hG hg₀
  have hsq : 2 * (8 * g - 8) ^ 2 ≤ G^[5] b :=
    hG.aux_sym_351 (hG.aux_le_lem_107 (x := 2) (i := 2) (by norm_num))
      (hG.aux_sym_32 hn (hG.aux_le_lem_107 (x := 2) (i := 1) (by norm_num)))
  have hN : 2 * (8 * g - 8) ^ 2 + 2 ≤ G^[6] b := hG.aux_sym_266 hsq (hG.aux_le_lem_107 (x := 2) (i := 3) (by norm_num))
  have hΓ : Nat.card (Fin 2 ⊕ aux_sym_6503 g d) ≤ G^[9] b :=
    hG.card_le_lem_150 (hG.card_le_lem_283 (hG.aux_le_lem_107 (x := 2) (i := 6) (by norm_num))) (aux_le_lem_2075 hG hg₀ hd₀)
  obtain ⟨aux_sym_4509, _, wt, aux_sym_1698, sec, aux_sym_8720, inf, aux_sym_6531, β, basis, aux_sym_702, h_step_44835, h_step_38061, h_step_31574, hsize⟩ :=
    lt_of_card_lem_2 hG (i := 9) hg (Fin 2 ⊕ aux_sym_6503 g d) Sum.inl r (2 * (8 * g - 8) ^ 2).factorial
      (Nat.factorial_pos _) (hG.up hg₀ (by omega)) hΓ (hG.up (hrN.trans hN) (by omega))
      (hG.up (hG.aux_le_lem_55 hsq) (by omega))
  let s : AuxNs1294 := ⟨⟨g, hg, Fin 2 ⊕ aux_sym_6503 g d, Sum.inl, aux_sym_4509, wt, aux_sym_1698, sec, aux_sym_8720, inf, aux_sym_6531⟩, β, basis,
    aux_sym_702⟩
  have hsize' : s.AuxNs5898 (aux_sym_1727^[6] G b) :=
    hsize.mono (hG.aux_le_lem_8421 (k := 1) (hG.aux_le_lem_498 (n := 39) (by norm_num) le_rfl) (by norm_num))
  obtain ⟨C, h_step_1631, h_step_43722⟩ : ∃ C : AuxNs3311 (s := s) γ X e,
      C.π = polyDef_189 (2 * (8 * g - 8) ^ 2) (polyDef_12 (2 * (8 * g - 8) ^ 2) (polyDef_142 (8 * g - 8) E₀)) ∧
        C.a = fun k => aux_sym_5600 (first (Fin.cast h_step_44835 k)) := by
    refine aux_sym_2482.eq_of_poly_alg_hom_lem_2 (s := s) γ hγ h_step_35869 h_step_20940 hC hS h_step_38061 (h_step_44835 ▸ aux_sym_4352)
      (hinj.comp (Fin.cast_injective h_step_44835)) (fun i => ?_) (fun l hl => ?_)
    · obtain ⟨k, hk⟩ := aux_sym_3246 (Fin.castAdd 2 i)
      refine ⟨Fin.cast h_step_44835.symm k, ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [hk]
      exact Fin.append_left _ _ i
    · obtain ⟨l₁, l₂, hfp, h₁, h₂⟩ := aux_sym_2482.aux_exists_lem_255 hg hX he hl
      refine ⟨Sum.inr l₁, Sum.inr l₂, ?_⟩
      simpa [γ, h₁, h₂] using hfp
  have h_step_46747 : (auxDef_6454 X.F J).aux_sym_3472.size E₀ ≤ G^[5 + 30] b :=
    aux_sym_2482.AuxNs6201.aux_le_lem_3743 hG hg (hG.up hg₀ (by omega)) (hG.up hd₀ (by omega)) (aux_le_lem_9565 hG hg₀)
      he.toAuxStruct h_step_35869
  obtain ⟨hπ, aux_sym_1515⟩ := le_of_number_field_poly_lem_6 (F := X.F) (J := J) hG (hG.up hn (by omega))
    (hG.up hsq (by omega)) h_step_46747
  let V : AuxStruct320 s d Unit :=
    { aux_sym_7090 := γ
      X := fun _ => X
      J := fun _ => J
      e := fun _ => e
      C := fun _ => C
      size_le := fun _ => aux_sym_5952
      admissible := fun _ => he
      aux_sym_10512 := fun _ => mem_of_number_field_lem_8 J _
      aux_sym_1144 := fun _ => mem_of_number_field_lem_8 J _ }
  have hV : V.AuxNs5898 (aux_sym_1727^[6] G b) := by
    refine ⟨fun _ => ?_, fun _ k => ?_⟩
    · show (auxDef_6454 X.F J).aux_decl_80.size C.π ≤ _
      rw [h_step_1631]
      exact aux_le_lem_353 hG hπ
    · show (auxDef_6454 X.F J).size (C.a k) ≤ _
      rw [h_step_43722]
      show (auxDef_6454 X.F J).size (aux_sym_5600 (first (Fin.cast h_step_44835 k))) ≤ _
      generalize first (Fin.cast h_step_44835 k) = j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [aux_sym_5600, Fin.append_left]
        exact aux_le_lem_353 hG (aux_sym_1515 i)
      · have h0 : (auxDef_6454 X.F J).size (aux_sym_5600 (Fin.natAdd _ i)) ≤ G^[0] b := by
          fin_cases i
          · simp [aux_sym_5600]
          · simp [aux_sym_5600]
        exact hG.aux_le_lem_1728 6 h0
  exact h s h_step_31574 hsize' V hV rfl rfl

end aux_sym_5167.aux_sym_3096
