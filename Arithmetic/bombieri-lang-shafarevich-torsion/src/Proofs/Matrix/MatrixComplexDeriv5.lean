import Proofs.Matrix.MatrixDetTrace4
import Proofs.Convex.ConvexMatrixLinearMapEq2
import Proofs.NumberField.NumberFieldMatrixFinrank13
import Proofs.Matrix.MatrixDetComplex12
import Proofs.LinearMap.LinearMapComplexOption
import Proofs.Matrix.MatrixComplexExists
import Proofs.Matrix.MatrixTraceComplex
import Proofs.Matrix.MatrixComplexFinset3

namespace AuxNs4304

open AuxNs2092.K Matrix

open AuxNs2315 Filter Topology

variable {g N M R : ℕ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}

theorem AuxNs5445.aux_lem_32612 (hP : matrixComplexDef_175) (hA : matrixComplexDef_11) (hC : matrixComplexDef_169) (hB : auxDef_6611)
    (hE : auxDef_10608) (h : AuxNs5445 N R F) (hR : R ≠ 0) (hM : M ≠ 0) (h₄ : 4 ∣ N) (hN : N ∣ M) :
    numberFieldDef_87 g N M (auxDef_629 (auxDef_3319 g M R)) := by
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans (h₄.trans hN))
  refine of_number_field_matrix_lem_2 hP hC hM (h₄.trans hN) fun L _ _ i Ω l χ u w α β h_step_54887 hχ hα hu hw => ?_
  have ha : AuxNs56 M (aux_decl_185 M l) 0 := aux_iff_lem_286.2 ⟨l, rfl⟩
  obtain ⟨S, _, δ, card, mod, all⟩ := aux_lem_1074 hP hM h₂ hN ha χ
  have red : ∀ Ω, aux_sym_4990 Ω → ∃ s ξ, aux_decl_145 M ξ ∈ F ∧ ∃ c : ℂ, c ≠ 0 ∧
      aux_sym_104 N M (aux_decl_185 M l) χ (aux_sym_3864 Ω) = c • aux_sym_104 N M (aux_decl_185 M l) χ ((δ s).auxDef_10582 (aux_decl_145 M ξ)) := fun Ω h_step_54887 => by
    obtain ⟨Ω', hF, st⟩ := h.reduce Ω h_step_54887
    obtain ⟨γ, h₁, h₃⟩ := hA g Ω Ω' h_step_54887 st
    obtain ⟨s, hs⟩ := all γ h₁
    obtain ⟨ξ, rfl⟩ := eq_of_matrix_complex_lem_190 hM (h.aux_sym_5808 _ hF).1
    exact ⟨s, ξ, hF, hs _ (h.aux_sym_5808 _ hF) ▸ h₃.complex_ne_zero_lem_18 hP h_step_54887 (h.aux_sym_5808 _ hF)⟩
  have back : ∀ s Ω', aux_sym_4990 Ω' → ∃ Ω, aux_sym_4990 Ω ∧ ∃ c : ℂ, c ≠ 0 ∧
      aux_sym_104 N M (aux_decl_185 M l) χ ((δ s).auxDef_10582 Ω') = c • aux_sym_104 N M (aux_decl_185 M l) χ (aux_sym_3864 Ω) := fun s Ω' h' => by
    obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 Ω' h'
    obtain ⟨c, hc, e⟩ := h₃.complex_ne_zero_lem_18 (N := N) (a := aux_decl_185 M l) (χ := χ) hP h₁ h'
    exact ⟨Ω, h₁, c⁻¹, inv_ne_zero hc, by rw [e, inv_smul_smul₀ hc]⟩
  let X : System (Sym2 (Fin g)) (optionDef_55 g N M) S (auxDef_3319 g M R) :=
    { domain := {ξ | aux_sym_4990 (aux_decl_145 M ξ)}
      reduced := {ξ | aux_decl_145 M ξ ∈ F}
      value := fun s ξ => aux_sym_104 N M (aux_decl_185 M l) χ ((δ s).auxDef_10582 (aux_decl_145 M ξ))
      pos := by unfold auxDef_3319; positivity
      aux_sym_5335 := by
        rw [Sym2.card, Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans (Nat.le_add_left _ _)
      aux_sym_3852 := card.trans (by unfold auxDef_3319; omega)
      isOpen := complex_lem_76
      isPreconnected := complex_lem_195
      fld_1919 := fun ξ hξ => h.aux_sym_5808 _ hξ
      aux_sym_3319 := fun ξ hξ t ht => of_complex_lem_55 hξ ht
      aux_sym_1989 := fun s i => (aux_lem_23808 hP hE hM h₂ hN ha i).mono (by unfold auxDef_3319; omega)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨Ω', h₃, h₅⟩ := (mod s').1 Ω h₁
        obtain ⟨d, hd, e'⟩ := h₅.complex_ne_zero_lem_18 (N := N) (a := aux_decl_185 M l) (χ := χ) hP h₁ h₃
        obtain ⟨aux_sym_444, rfl⟩ := eq_of_matrix_complex_lem_190 hM h₃.1
        exact ⟨aux_sym_444, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨s', aux_sym_444, h₃, d, hd, e'⟩ := red Ω h₁
        exact ⟨s', aux_sym_444, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      lower := fun ξ hξ t ht => by
        have k := (h.fld_801 _ hξ).shift hR (B := auxDef_3319 g M R) (by unfold auxDef_3319; omega) ht
        refine ⟨k.aux_sym_178 (by positivity), fun s => (norm_le_lem_254 hB hM hR k).trans ?_⟩
        refine (le_mul_of_one_le_right (Nat.cast_nonneg _)
          (h.norm_le_lem_150 (a := aux_decl_185 M l) (χ := χ) (γ := δ s) hP hM h₂ hN hξ)).trans ?_
        rw [← mul_assoc, mul_comm (aux_sym_4085 g M R : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast show 2 ^ auxDef_8194 g * aux_sym_4085 g M R ≤ auxDef_3319 g M R by unfold auxDef_3319; omega }
  have hNM := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN
  have hb : M ^ (2 * g * (g + 2)) ≤ auxDef_3319 g M R := by unfold auxDef_3319; omega
  obtain ⟨s, ξ, hξ, e⟩ := red Ω h_step_54887
  refine aux_lem_2919 _ _ _ _ _ _ X (.inr ∘ .inr) (.inr ∘ .inl) (le_trans ?_ hb) (le_trans ?_ hb)
    (fun s ξ hξ c v hd => ?_) (fun b s ε hε => ?_) L i u w _ ⟨s, ξ, h.aux_sym_5808 _ hξ, e⟩ α β hα hu hw
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    calc (N ^ g * N ^ g) ^ (g + 1) * (M ^ g * M ^ g) ≤ (M ^ g * M ^ g) ^ (g + 1) * (M ^ g * M ^ g) := by gcongr
      _ = _ := by ring
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM) (by nlinarith)
  · have line : DifferentiableAt ℂ (fun t : ℂ => ξ + t • v) 0 := by fun_prop
    have aux_sym_3679 : ∀ᶠ t : ℂ in 𝓝 0, aux_sym_4990 (aux_decl_145 M (ξ + t • v)) :=
      line.continuousAt.eventually (complex_lem_76.mem_nhds (by simpa using h.aux_sym_5808 _ hξ))
    refine aux_eq_zero_lem_1204 hM (h.eq_zero_of_complex_deriv_lem_16 (a := aux_decl_185 M l) (χ := χ) (γ := δ s) (c := c)
      hP hM h₂ hN hξ (of_complex_lem_542 v)
      (by simpa only [eq_of_complex_lem_1064] using aux_sym_3679) (fun b => ?_)
      (h.aux_ne_zero_lem_1167 hP hA hC hM h₂ hN (h.aux_sym_5808 _ hξ)) fun j => by simp only [← eq_of_complex_lem_1064]; exact hd j)
    have aux_sym_5420 := (hE g M b none).choose_spec.1.complex_lem_5 complex_lem_76 _ aux_sym_3679.self_of_nhds
    refine (aux_sym_5420.differentiableAt.comp 0 line).congr_of_eventuallyEq (aux_sym_3679.mono fun t ht => ?_)
    simp only [← eq_of_complex_lem_1064, Function.comp_apply, Option.elim, one_mul, (hP g _ ht _).1]
  · obtain ⟨r, hr⟩ := h.aux_le_lem_5584 (a := aux_decl_185 M l) (γ := δ s) hP hB hR hM h₂ hN hχ hε
    obtain ⟨K, k₁, k₂, k₃⟩ := h.compact r
    exact ⟨_, complex_compact_mem_of_matrix_lem hM k₁, fun ξ hξ => k₂ _ hξ,
      fun ξ hξ => h.aux_ne_zero_lem_1167 hP hA hC hM h₂ hN (k₂ _ hξ), fun ξ hξ k => k₃ _ hξ (hr _ hξ b k)⟩

theorem aux_lem_11325 : computableDef_57 := by
  obtain ⟨N, R, h₁, h₂, h⟩ := aux_decl_260
  refine ⟨N, fun g M => auxDef_629 (auxDef_3319 g M (R g)), h₁, computable_lem_870.comp
    (computable_lem_487 Computable.fst Computable.snd (h₂.comp Computable.fst)), fun g => ?_⟩
  obtain ⟨h₃, h₄, h₅, F, hF⟩ := h g
  exact ⟨h₃, h₄, hF.aux_lem_25421 aux_lem_27458 aux_lem_17252 h₃, fun M hM hN =>
    hF.aux_lem_32612 aux_lem_27458 aux_lem_17252 aux_lem_12432 aux_lem_14184 aux_lem_2177 h₅ hM
      ((show 4 ∣ 8 by norm_num).trans h₄) hN⟩

end AuxNs4304
